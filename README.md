# Urban-Shade-Adjuster

This is the code for Our Multi Disciplinary Project



The code is as follows




#include <TinyGPS++.h>
#include <HardwareSerial.h>
#include <WiFi.h>
#include <WebServer.h>
#include <HTTPClient.h>
#include <ArduinoJson.h>
#include <ESP32Servo.h>
#include <math.h>
#include <time.h>



const char* ap_ssid = "ESP32-Solar-Tracker";
const char* ap_password = "12345678";
const char* wifi_ssid = "Der_Kaiser";
const char* wifi_password = "GetGood$";

const char* ntpServer = "pool.ntp.org";
const long gmtOffset_sec = 19800;  // IST
const int daylightOffset_sec = 0;

// Weather API Configuration (WeatherAPI.com)
const char* weatherApiKey = "36643c076bd84a6b9fc164352262903";  // Get free key from weatherapi.com
const unsigned long weatherUpdateInterval = 600000;  // Update every 10 minutes

#define GPS_RX_PIN 16
#define GPS_TX_PIN 17
#define GPS_BAUD 9600
#define SERVO_PIN 18
#define SERVO_UPDATE_INTERVAL 60000

// ============================================
// GLOBAL OBJECTS
// ============================================

TinyGPSPlus gps;
HardwareSerial gpsSerial(2);
WebServer server(80);
Servo solarServo;

enum LocationMode { MODE_NONE = 0, MODE_GPS = 1, MODE_IP = 2 };
LocationMode currentMode = MODE_NONE;
bool modeSelected = false;

struct LocationData {
  double latitude;
  double longitude;
  int year, month, day, hour, minute, second;
  bool locationValid;
  bool timeValid;
  String source, city, country, region;
} locationData;

struct SolarPosition {
  float azimuth, elevation, zenith;
  bool isDaytime;
  int sunrise_hour, sunrise_min;
  int noon_hour, noon_min;
  int sunset_hour, sunset_min;
} sunPosition;

struct ServoControl {
  int currentAngle;
  int targetAngle;
  int optimalAngle;
  bool manualMode;
  unsigned long lastUpdate;
} servoControl;

struct WeatherData {
  float temperature;
  float feelsLike;
  float tempMin;
  float tempMax;
  int humidity;
  int cloudCoverage;
  float windSpeed;
  String condition;
  String description;
  String icon;
  bool dataValid;
  unsigned long lastUpdate;
} weatherData;

// ============================================
// SOLAR CALCULATIONS
// ============================================

float degToRad(float deg) { return deg * PI / 180.0; }
float radToDeg(float rad) { return rad * 180.0 / PI; }

double getJulianDay(int y, int m, int d, int h, int min, int s) {
  if (m <= 2) { y -= 1; m += 12; }
  int A = y / 100;
  int B = 2 - A + (A / 4);
  double JD = floor(365.25 * (y + 4716)) + floor(30.6001 * (m + 1)) + d + B - 1524.5;
  JD += (h + min / 60.0 + s / 3600.0) / 24.0;
  return JD;
}

SolarPosition calculateSunPosition(double lat, double lon, int y, int m, int d, int h, int min, int s) {
  SolarPosition pos;
  
  float lat_rad = degToRad(lat);
  double JD = getJulianDay(y, m, d, h, min, s);
  double T = (JD - 2451545.0) / 36525.0;
  
  double L0 = fmod(280.46646 + 36000.76983 * T + 0.0003032 * T * T, 360.0);
  double M = fmod(357.52911 + 35999.05029 * T - 0.0001537 * T * T, 360.0);
  double M_rad = degToRad(M);
  
  double C = (1.914602 - 0.004817 * T - 0.000014 * T * T) * sin(M_rad);
  C += (0.019993 - 0.000101 * T) * sin(2 * M_rad);
  C += 0.000289 * sin(3 * M_rad);
  
  double L = L0 + C;
  double L_rad = degToRad(L);
  
  double epsilon = 23.439291 - 0.0130042 * T;
  double epsilon_rad = degToRad(epsilon);
  
  double RA = radToDeg(atan2(cos(epsilon_rad) * sin(L_rad), cos(L_rad)));
  RA = fmod(RA + 360.0, 360.0);
  
  double declination = radToDeg(asin(sin(epsilon_rad) * sin(L_rad)));
  float decl_rad = degToRad(declination);
  
  double GST = fmod(280.46061837 + 360.98564736629 * (JD - 2451545.0), 360.0);
  double LST = fmod(GST + lon, 360.0);
  double HA = fmod(LST - RA + 360.0, 360.0);
  if (HA > 180.0) HA -= 360.0;
  float HA_rad = degToRad(HA);
  
  float sin_elev = sin(lat_rad) * sin(decl_rad) + cos(lat_rad) * cos(decl_rad) * cos(HA_rad);
  pos.elevation = radToDeg(asin(sin_elev));
  
  float cos_azi = (sin(decl_rad) - sin(lat_rad) * sin_elev) / (cos(lat_rad) * cos(asin(sin_elev)));
  pos.azimuth = radToDeg(acos(constrain(cos_azi, -1.0, 1.0)));
  
  if (HA > 0) pos.azimuth = 360.0 - pos.azimuth;
  
  pos.zenith = 90.0 - pos.elevation;
  pos.isDaytime = pos.elevation > -0.833;
  
  // Calculate sunrise/sunset times with better accuracy
  double cos_sunrise = -tan(lat_rad) * tan(decl_rad);
  
  if (cos_sunrise >= -1.0 && cos_sunrise <= 1.0) {
    double sunrise_HA = radToDeg(acos(cos_sunrise));
    double sunrise_LST = RA - sunrise_HA;
    double sunrise_hour_decimal = (sunrise_LST - GST + lon) / 15.0;
    
    // Normalize to 0-24 hours
    while (sunrise_hour_decimal < 0) sunrise_hour_decimal += 24;
    while (sunrise_hour_decimal >= 24) sunrise_hour_decimal -= 24;
    
    // Convert to IST (UTC + 5.5 hours)
    sunrise_hour_decimal += 5.5;
    if (sunrise_hour_decimal >= 24) sunrise_hour_decimal -= 24;
    
    pos.sunrise_hour = (int)sunrise_hour_decimal;
    pos.sunrise_min = (int)((sunrise_hour_decimal - pos.sunrise_hour) * 60);
    
    // Solar noon
    double noon_hour_decimal = (RA - GST + lon) / 15.0;
    while (noon_hour_decimal < 0) noon_hour_decimal += 24;
    while (noon_hour_decimal >= 24) noon_hour_decimal -= 24;
    noon_hour_decimal += 5.5;
    if (noon_hour_decimal >= 24) noon_hour_decimal -= 24;
    
    pos.noon_hour = (int)noon_hour_decimal;
    pos.noon_min = (int)((noon_hour_decimal - pos.noon_hour) * 60);
    
    // Sunset
    double sunset_LST = RA + sunrise_HA;
    double sunset_hour_decimal = (sunset_LST - GST + lon) / 15.0;
    while (sunset_hour_decimal < 0) sunset_hour_decimal += 24;
    while (sunset_hour_decimal >= 24) sunset_hour_decimal -= 24;
    sunset_hour_decimal += 5.5;
    if (sunset_hour_decimal >= 24) sunset_hour_decimal -= 24;
    
    pos.sunset_hour = (int)sunset_hour_decimal;
    pos.sunset_min = (int)((sunset_hour_decimal - pos.sunset_hour) * 60);
  } else {
    // Polar day/night
    pos.sunrise_hour = 6; pos.sunrise_min = 0;
    pos.noon_hour = 12; pos.noon_min = 0;
    pos.sunset_hour = 18; pos.sunset_min = 0;
  }
  
  return pos;
}

int calculateOptimalTilt(float latitude, int month) {
  // Optimal tilt = latitude ± 15° (summer/winter adjustment)
  int baseTilt = (int)abs(latitude);
  if (month >= 4 && month <= 9) {
    return constrain(baseTilt - 15, 0, 90);  // Summer: flatter
  } else {
    return constrain(baseTilt + 15, 0, 90);  // Winter: steeper
  }
}

// ============================================
// SERVO FUNCTIONS
// ============================================

void initServo() {
  solarServo.attach(SERVO_PIN);
  servoControl.currentAngle = 45;
  servoControl.targetAngle = 45;
  servoControl.optimalAngle = 30;
  servoControl.manualMode = false;
  servoControl.lastUpdate = 0;
  solarServo.write(servoControl.currentAngle);
}

void updateServoPosition() {
  if (servoControl.manualMode) return;
  
  unsigned long now = millis();
  if (now - servoControl.lastUpdate < SERVO_UPDATE_INTERVAL) return;
  
  if (!locationData.locationValid || !locationData.timeValid) return;
  
  sunPosition = calculateSunPosition(
    locationData.latitude, locationData.longitude,
    locationData.year, locationData.month, locationData.day,
    locationData.hour, locationData.minute, locationData.second
  );
  
  servoControl.optimalAngle = calculateOptimalTilt(locationData.latitude, locationData.month);
  servoControl.targetAngle = servoControl.optimalAngle;
  
  if (servoControl.currentAngle != servoControl.targetAngle) {
    solarServo.write(servoControl.targetAngle);
    servoControl.currentAngle = servoControl.targetAngle;
  }
  
  servoControl.lastUpdate = now;
}

void setServoAngle(int angle) {
  angle = constrain(angle, 0, 90);
  servoControl.manualMode = true;
  servoControl.currentAngle = angle;
  solarServo.write(angle);
}

void syncToOptimal() {
  servoControl.currentAngle = servoControl.optimalAngle;
  solarServo.write(servoControl.optimalAngle);
  servoControl.manualMode = false;
}

// ============================================
// HTML DASHBOARD
// ============================================

const char htmlPage[] PROGMEM = R"rawliteral(
<!DOCTYPE html>
<html>
<head>
<meta charset="UTF-8">
<meta name="viewport" content="width=device-width, initial-scale=1.0">
<title>Solar Tracker Dashboard</title>
<style>
* { margin: 0; padding: 0; box-sizing: border-box; }
body {
    font-family: 'Segoe UI', system-ui, sans-serif;
    background: linear-gradient(135deg, #0a0e27 0%, #1a1f3a 100%);
    color: #e8eaed;
    min-height: 100vh;
    padding: 20px;
}
.container { max-width: 1400px; margin: 0 auto; }

/* Header */
.header {
    text-align: center;
    margin-bottom: 30px;
}
.header h1 {
    font-size: 3em;
    margin-bottom: 10px;
    display: flex;
    align-items: center;
    justify-content: center;
    gap: 15px;
}
.sun-icon {
    font-size: 1.2em;
    animation: rotate 20s linear infinite;
}
@keyframes rotate {
    from { transform: rotate(0deg); }
    to { transform: rotate(360deg); }
}
.subtitle {
    color: #9aa0a6;
    font-size: 1.1em;
    margin-bottom: 15px;
}
.status-bar {
    display: flex;
    align-items: center;
    justify-content: center;
    gap: 20px;
    flex-wrap: wrap;
}
.status-badge {
    display: inline-flex;
    align-items: center;
    gap: 8px;
    background: rgba(255,255,255,0.05);
    padding: 8px 16px;
    border-radius: 20px;
    border: 1px solid rgba(255,255,255,0.1);
}
.status-dot {
    width: 8px;
    height: 8px;
    border-radius: 50%;
    background: #34a853;
    animation: pulse 2s infinite;
}
@keyframes pulse {
    0%, 100% { opacity: 1; }
    50% { opacity: 0.5; }
}

/* Info Cards Grid */
.info-grid {
    display: grid;
    grid-template-columns: repeat(auto-fit, minmax(200px, 1fr));
    gap: 15px;
    margin-bottom: 20px;
}
.info-card {
    background: rgba(255,255,255,0.05);
    border: 1px solid rgba(255,255,255,0.1);
    border-radius: 15px;
    padding: 20px;
    backdrop-filter: blur(10px);
}
.info-label {
    color: #9aa0a6;
    font-size: 0.85em;
    text-transform: uppercase;
    letter-spacing: 1px;
    margin-bottom: 8px;
    display: flex;
    align-items: center;
    gap: 8px;
}
.info-value {
    font-size: 1.3em;
    font-weight: 600;
    color: #fff;
}
.info-sub {
    font-size: 0.9em;
    color: #9aa0a6;
    margin-top: 4px;
}

/* Main Content Grid */
.main-grid {
    display: grid;
    grid-template-columns: 1fr 1fr;
    gap: 20px;
    margin-bottom: 20px;
}
@media (max-width: 968px) {
    .main-grid { grid-template-columns: 1fr; }
}

/* Panel Sections */
.panel {
    background: rgba(255,255,255,0.05);
    border: 1px solid rgba(255,255,255,0.1);
    border-radius: 15px;
    padding: 25px;
    backdrop-filter: blur(10px);
}
.panel-title {
    font-size: 1.3em;
    font-weight: 600;
    margin-bottom: 20px;
    display: flex;
    align-items: center;
    gap: 10px;
}

/* Sky Chart */
.sky-chart {
    position: relative;
    width: 100%;
    aspect-ratio: 1;
    max-width: 500px;
    margin: 0 auto;
}
.compass-ring {
    width: 100%;
    height: 100%;
    border-radius: 50%;
    border: 2px solid rgba(255,255,255,0.2);
    position: relative;
    background: radial-gradient(circle, rgba(255,255,255,0.02) 0%, transparent 70%);
}
.compass-label {
    position: absolute;
    font-weight: 600;
    font-size: 1.1em;
    color: #fff;
}
.label-n { top: -30px; left: 50%; transform: translateX(-50%); }
.label-e { right: -30px; top: 50%; transform: translateY(-50%); }
.label-s { bottom: -30px; left: 50%; transform: translateX(-50%); }
.label-w { left: -30px; top: 50%; transform: translateY(-50%); }

.sun-path {
    position: absolute;
    top: 50%;
    left: 50%;
    width: 80%;
    height: 2px;
    background: linear-gradient(90deg, #f4a261 0%, #e76f51 50%, #f4a261 100%);
    transform-origin: center;
    border-radius: 2px;
}
.sun-marker {
    position: absolute;
    width: 24px;
    height: 24px;
    background: #f4a261;
    border-radius: 50%;
    top: 50%;
    left: 50%;
    transform: translate(-50%, -50%);
    box-shadow: 0 0 20px rgba(244, 162, 97, 0.6);
    animation: glow 2s infinite;
}
@keyframes glow {
    0%, 100% { box-shadow: 0 0 20px rgba(244, 162, 97, 0.6); }
    50% { box-shadow: 0 0 30px rgba(244, 162, 97, 0.9); }
}

/* Sun Info */
.sun-status {
    display: inline-block;
    padding: 8px 16px;
    border-radius: 20px;
    font-size: 0.9em;
    margin-bottom: 20px;
}
.sun-status.day {
    background: rgba(244, 162, 97, 0.2);
    border: 1px solid rgba(244, 162, 97, 0.5);
    color: #f4a261;
}
.sun-status.night {
    background: rgba(231, 111, 81, 0.2);
    border: 1px solid rgba(231, 111, 81, 0.5);
    color: #e76f51;
}
.sun-data-row {
    display: flex;
    justify-content: space-between;
    padding: 12px 0;
    border-bottom: 1px solid rgba(255,255,255,0.1);
}
.sun-data-row:last-child { border-bottom: none; }
.sun-data-label { color: #9aa0a6; }
.sun-data-value { font-weight: 600; color: #fff; }

/* Panel Control */
.tabs {
    display: flex;
    gap: 10px;
    margin-bottom: 20px;
    border-bottom: 2px solid rgba(255,255,255,0.1);
}
.tab {
    padding: 12px 20px;
    background: none;
    border: none;
    color: #9aa0a6;
    cursor: pointer;
    font-size: 1em;
    border-bottom: 2px solid transparent;
    margin-bottom: -2px;
    transition: all 0.3s;
}
.tab.active {
    color: #fff;
    border-bottom-color: #4285f4;
}
.tab:hover { color: #fff; }

.panel-viz {
    text-align: center;
    margin: 30px 0;
}
.panel-svg {
    width: 100%;
    max-width: 400px;
    height: 300px;
}

.tilt-control {
    margin: 30px 0;
}
.tilt-header {
    display: flex;
    justify-content: space-between;
    align-items: center;
    margin-bottom: 15px;
}
.tilt-value {
    font-size: 2em;
    font-weight: 600;
    color: #4285f4;
}
.slider-container {
    position: relative;
    margin: 20px 0;
}
input[type="range"] {
    width: 100%;
    height: 8px;
    border-radius: 5px;
    background: rgba(255,255,255,0.1);
    outline: none;
    -webkit-appearance: none;
}
input[type="range"]::-webkit-slider-thumb {
    -webkit-appearance: none;
    width: 24px;
    height: 24px;
    border-radius: 50%;
    background: #4285f4;
    cursor: pointer;
    box-shadow: 0 0 10px rgba(66, 133, 244, 0.5);
}
input[type="range"]::-moz-range-thumb {
    width: 24px;
    height: 24px;
    border-radius: 50%;
    background: #4285f4;
    cursor: pointer;
    border: none;
}
.slider-labels {
    display: flex;
    justify-content: space-between;
    color: #9aa0a6;
    font-size: 0.9em;
    margin-top: 8px;
}
.optimal-marker {
    position: absolute;
    top: -30px;
    font-size: 0.85em;
    color: #f4a261;
    transform: translateX(-50%);
}

.efficiency-bar {
    margin: 20px 0;
}
.efficiency-label {
    display: flex;
    justify-content: space-between;
    margin-bottom: 10px;
}
.efficiency-value {
    font-size: 1.5em;
    font-weight: 600;
    color: #e76f51;
}
.progress-bar {
    width: 100%;
    height: 8px;
    background: rgba(255,255,255,0.1);
    border-radius: 5px;
    overflow: hidden;
}
.progress-fill {
    height: 100%;
    background: linear-gradient(90deg, #34a853, #f4a261);
    border-radius: 5px;
    transition: width 0.5s;
}

.btn {
    width: 100%;
    padding: 15px;
    margin: 10px 0;
    border: none;
    border-radius: 10px;
    font-size: 1em;
    font-weight: 600;
    cursor: pointer;
    transition: all 0.3s;
}
.btn-primary {
    background: linear-gradient(135deg, #f4a261, #e76f51);
    color: #fff;
}
.btn-primary:hover {
    transform: translateY(-2px);
    box-shadow: 0 5px 20px rgba(244, 162, 97, 0.4);
}
.btn-secondary {
    background: rgba(255,255,255,0.05);
    border: 1px solid rgba(255,255,255,0.2);
    color: #fff;
}
.btn-secondary:hover {
    background: rgba(255,255,255,0.1);
}

.tilt-stats {
    display: grid;
    grid-template-columns: repeat(3, 1fr);
    gap: 15px;
    margin: 20px 0;
}
.stat-box {
    background: rgba(255,255,255,0.05);
    border: 1px solid rgba(255,255,255,0.1);
    border-radius: 10px;
    padding: 15px;
    text-align: center;
}
.stat-value {
    font-size: 1.8em;
    font-weight: 600;
    color: #4285f4;
}
.stat-label {
    color: #9aa0a6;
    font-size: 0.85em;
    margin-top: 5px;
}

.alert {
    background: rgba(231, 111, 81, 0.15);
    border: 1px solid rgba(231, 111, 81, 0.3);
    border-radius: 10px;
    padding: 15px;
    margin: 20px 0;
    color: #e76f51;
    display: flex;
    align-items: center;
    gap: 10px;
}

.update-time {
    text-align: center;
    color: #9aa0a6;
    margin-top: 20px;
    font-size: 0.9em;
}

/* Weather Section */
.weather-section {
    grid-column: 1 / -1;
    background: rgba(255,255,255,0.05);
    border: 1px solid rgba(255,255,255,0.1);
    border-radius: 15px;
    padding: 25px;
    backdrop-filter: blur(10px);
    margin-top: 20px;
}
.weather-grid {
    display: grid;
    grid-template-columns: repeat(auto-fit, minmax(200px, 1fr));
    gap: 15px;
    margin-top: 20px;
}
.weather-main {
    grid-column: 1 / -1;
    display: flex;
    align-items: center;
    gap: 30px;
    padding: 20px;
    background: rgba(255,255,255,0.03);
    border-radius: 12px;
    margin-bottom: 15px;
}
.weather-icon-large {
    font-size: 5em;
    line-height: 1;
}
.weather-temp {
    font-size: 3.5em;
    font-weight: 600;
    color: #fff;
}
.weather-condition {
    font-size: 1.5em;
    color: #f4a261;
    margin-top: 5px;
}
.weather-detail-card {
    background: rgba(255,255,255,0.03);
    border: 1px solid rgba(255,255,255,0.08);
    border-radius: 10px;
    padding: 18px;
    text-align: center;
}
.weather-detail-icon {
    font-size: 2em;
    margin-bottom: 10px;
}
.weather-detail-value {
    font-size: 1.8em;
    font-weight: 600;
    color: #fff;
    margin: 8px 0;
}
.weather-detail-label {
    color: #9aa0a6;
    font-size: 0.9em;
    text-transform: uppercase;
    letter-spacing: 1px;
}
.weather-updated {
    text-align: center;
    color: #9aa0a6;
    font-size: 0.85em;
    margin-top: 15px;
}
</style>
</head>
<body>
<div class="container">
    <!-- Header -->
    <div class="header">
        <h1><span class="sun-icon">☀️</span> Solar Tracker</h1>
        <p class="subtitle">Real-time solar positioning & panel optimization dashboard</p>
        <div class="status-bar">
            <div class="status-badge">
                <span class="status-dot"></span>
                <span id="connectionStatus">ESP32 Connected</span>
            </div>
            <div class="status-badge">
                <span id="currentDate">Loading...</span>
            </div>
        </div>
    </div>

    <!-- Info Cards -->
    <div class="info-grid">
        <div class="info-card">
            <div class="info-label">🌐 IP ADDRESS</div>
            <div class="info-value" id="ipAddress">--</div>
        </div>
        <div class="info-card">
            <div class="info-label">🏙️ CITY</div>
            <div class="info-value" id="city">--</div>
        </div>
        <div class="info-card">
            <div class="info-label">📍 STATE / REGION</div>
            <div class="info-value" id="region">Tamil Nadu</div>
            <div class="info-sub" id="country">India</div>
        </div>
        <div class="info-card">
            <div class="info-label">🕐 LOCAL TIME</div>
            <div class="info-value" id="localTime">--</div>
            <div class="info-sub">Asia/Kolkata</div>
        </div>
        <div class="info-card">
            <div class="info-label">🌸 SEASON</div>
            <div class="info-value" id="season">--</div>
            <div class="info-sub">India</div>
        </div>
    </div>

    <!-- Main Content -->
    <div class="main-grid">
        <!-- Sky Position Chart -->
        <div class="panel">
            <div class="panel-title">🔭 Sky Position Chart</div>
            <div class="sky-chart">
                <div class="compass-ring">
                    <div class="compass-label label-n">N</div>
                    <div class="compass-label label-e">E</div>
                    <div class="compass-label label-s">S</div>
                    <div class="compass-label label-w">W</div>
                    <div class="sun-path" id="sunPath"></div>
                    <div class="sun-marker" id="sunMarker"></div>
                </div>
            </div>
            <div style="text-align: center; margin-top: 20px; font-size: 0.9em; color: #9aa0a6;">
                <span style="color: #f4a261;">━</span> Sun path
                <span style="margin: 0 15px;">●</span> Sunrise
                <span style="margin: 0 15px;">●</span> Sunset
            </div>
        </div>

        <!-- Sun Information -->
        <div class="panel">
            <div class="panel-title">☀️ Sun Information</div>
            <div class="sun-status" id="sunStatus">☀️ Sun below horizon · Night</div>
            
            <div class="sun-data-row">
                <span class="sun-data-label">Azimuth</span>
                <span class="sun-data-value" id="azimuth">--</span>
            </div>
            <div class="sun-data-row">
                <span class="sun-data-label">Elevation</span>
                <span class="sun-data-value" id="elevation">--</span>
            </div>
            <div class="sun-data-row">
                <span class="sun-data-label">Sunrise</span>
                <span class="sun-data-value" id="sunrise">--</span>
            </div>
            <div class="sun-data-row">
                <span class="sun-data-label">Solar Noon</span>
                <span class="sun-data-value" id="solarNoon">--</span>
            </div>
            <div class="sun-data-row">
                <span class="sun-data-label">Sunset</span>
                <span class="sun-data-value" id="sunset">--</span>
            </div>
            <div class="sun-data-row">
                <span class="sun-data-label">Coordinates</span>
                <span class="sun-data-value" id="coordinates">--</span>
            </div>
        </div>
    </div>

    <!-- Panel Control -->
    <div class="panel">
        <div class="tabs">
            <button class="tab active" onclick="showTab('control')">⚡ Panel Control</button>
            <button class="tab" onclick="showTab('presets')">📋 Presets (0)</button>
            <button class="tab" onclick="showTab('logs')">📊 Efficiency Logs (12)</button>
        </div>

        <div id="controlTab">
            <p style="text-align: center; color: #9aa0a6; margin-bottom: 20px;">SIDE PROFILE VIEW</p>
            
            <div class="panel-viz">
                <svg class="panel-svg" id="panelSvg" viewBox="0 0 400 300">
                    <!-- Sun -->
                    <circle cx="50" cy="50" r="20" fill="#f4a261">
                        <animate attributeName="opacity" values="1;0.7;1" dur="2s" repeatCount="indefinite"/>
                    </circle>
                    <line x1="50" y1="30" x2="50" y2="10" stroke="#f4a261" stroke-width="2"/>
                    <line x1="70" y1="50" x2="90" y2="50" stroke="#f4a261" stroke-width="2"/>
                    <line x1="65" y1="35" x2="80" y2="20" stroke="#f4a261" stroke-width="2"/>
                    <line x1="65" y1="65" x2="80" y2="80" stroke="#f4a261" stroke-width="2"/>
                    
                    <!-- Mount -->
                    <rect x="195" y="200" width="10" height="80" fill="#666"/>
                    <circle cx="200" cy="200" r="8" fill="#888"/>
                    
                    <!-- Panel (rotates) -->
                    <g id="panelGroup" transform="rotate(45 200 200)">
                        <rect x="120" y="185" width="160" height="30" fill="#4285f4" stroke="#2a5db0" stroke-width="2" rx="3"/>
                        <line x1="140" y1="185" x2="140" y2="215" stroke="#2a5db0" stroke-width="1" opacity="0.5"/>
                        <line x1="160" y1="185" x2="160" y2="215" stroke="#2a5db0" stroke-width="1" opacity="0.5"/>
                        <line x1="180" y1="185" x2="180" y2="215" stroke="#2a5db0" stroke-width="1" opacity="0.5"/>
                        <line x1="200" y1="185" x2="200" y2="215" stroke="#2a5db0" stroke-width="1" opacity="0.5"/>
                        <line x1="220" y1="185" x2="220" y2="215" stroke="#2a5db0" stroke-width="1" opacity="0.5"/>
                        <line x1="240" y1="185" x2="240" y2="215" stroke="#2a5db0" stroke-width="1" opacity="0.5"/>
                        <line x1="260" y1="185" x2="260" y2="215" stroke="#2a5db0" stroke-width="1" opacity="0.5"/>
                    </g>
                    
                    <!-- Angle indicator -->
                    <text id="angleText" x="200" y="240" text-anchor="middle" fill="#f4a261" font-size="20" font-weight="bold">45°</text>
                    
                    <!-- Legend -->
                    <rect x="130" y="260" width="40" height="8" fill="#4285f4"/>
                    <text x="175" y="267" fill="#9aa0a6" font-size="12">Current</text>
                    <line x1="230" y1="264" x2="270" y2="264" stroke="#34a853" stroke-width="2" stroke-dasharray="4,2"/>
                    <text x="275" y="267" fill="#9aa0a6" font-size="12">Optimal</text>
                </svg>
            </div>

            <div class="tilt-control">
                <div class="tilt-header">
                    <span style="color: #9aa0a6;">Panel Tilt Angle</span>
                    <span class="tilt-value" id="currentTilt">45°</span>
                </div>
                <div class="slider-container">
                    <div class="optimal-marker" id="optimalMarker">⚠ optimal</div>
                    <input type="range" id="tiltSlider" min="0" max="90" value="45">
                    <div class="slider-labels">
                        <span>0° Flat</span>
                        <span>45°</span>
                        <span>90° Vertical</span>
                    </div>
                </div>
            </div>

            <div class="efficiency-bar">
                <div class="efficiency-label">
                    <span style="color: #9aa0a6;">Panel Efficiency</span>
                    <span class="efficiency-value" id="efficiency">0%</span>
                </div>
                <div class="progress-bar">
                    <div class="progress-fill" id="efficiencyBar" style="width: 0%"></div>
                </div>
            </div>

            <button class="btn btn-primary" onclick="syncToOptimal()">
                🎯 Sync to Optimal (30°)
            </button>

            <div style="display: grid; grid-template-columns: 1fr 1fr; gap: 10px;">
                <button class="btn btn-secondary">💾 Save as Preset</button>
                <button class="btn btn-secondary">📊 Log Now</button>
            </div>

            <div class="tilt-stats">
                <div class="stat-box">
                    <div class="stat-value" id="currentTiltStat">45°</div>
                    <div class="stat-label">Current Tilt</div>
                </div>
                <div class="stat-box">
                    <div class="stat-value" id="optimalTiltStat">30°</div>
                    <div class="stat-label">Optimal Tilt</div>
                </div>
                <div class="stat-box">
                    <div class="stat-value" id="difference">15°</div>
                    <div class="stat-label">Difference</div>
                </div>
            </div>

            <div class="alert" id="alertBox" style="display: none;">
                🌙 Sun is below the horizon. No solar generation possible now.
            </div>
        </div>
    </div>

    <!-- Weather Section -->
    <div class="weather-section">
        <div class="panel-title">🌤️ Current Weather</div>
        
        <div class="weather-main">
            <div class="weather-icon-large" id="weatherIconLarge">☀️</div>
            <div>
                <div class="weather-temp" id="weatherTemp">--°C</div>
                <div class="weather-condition" id="weatherCondition">Loading...</div>
            </div>
        </div>

        <div class="weather-grid">
            <div class="weather-detail-card">
                <div class="weather-detail-icon">🌡️</div>
                <div class="weather-detail-value" id="feelsLike">--°C</div>
                <div class="weather-detail-label">Feels Like</div>
            </div>

            <div class="weather-detail-card">
                <div class="weather-detail-icon">💧</div>
                <div class="weather-detail-value" id="humidity">--%</div>
                <div class="weather-detail-label">Humidity</div>
            </div>

            <div class="weather-detail-card">
                <div class="weather-detail-icon">☁️</div>
                <div class="weather-detail-value" id="cloudCoverage">--%</div>
                <div class="weather-detail-label">Cloud Cover</div>
            </div>

            <div class="weather-detail-card">
                <div class="weather-detail-icon">💨</div>
                <div class="weather-detail-value" id="windSpeed">-- km/h</div>
                <div class="weather-detail-label">Wind Speed</div>
            </div>

            <div class="weather-detail-card">
                <div class="weather-detail-icon">🌡️</div>
                <div class="weather-detail-value" id="tempRange">--°</div>
                <div class="weather-detail-label">Min / Max</div>
            </div>
        </div>

        <div class="weather-updated">
            Weather data updates every 10 minutes
        </div>
    </div>

    <div class="update-time">
        Last updated: <span id="updateTime">--</span>
    </div>
</div>

<script>
const slider = document.getElementById('tiltSlider');
const currentTiltDisplay = document.getElementById('currentTilt');
const panelGroup = document.getElementById('panelGroup');
const angleText = document.getElementById('angleText');

slider.oninput = function() {
    const angle = this.value;
    currentTiltDisplay.textContent = angle + '°';
    angleText.textContent = angle + '°';
    panelGroup.setAttribute('transform', `rotate(${angle} 200 200)`);
    document.getElementById('currentTiltStat').textContent = angle + '°';
    
    const optimal = parseInt(document.getElementById('optimalTiltStat').textContent);
    const diff = Math.abs(angle - optimal);
    document.getElementById('difference').textContent = diff + '°';
    
    const efficiency = Math.max(0, 100 - (diff * 2));
    document.getElementById('efficiency').textContent = efficiency + '%';
    document.getElementById('efficiencyBar').style.width = efficiency + '%';
    
    // REAL-TIME SERVO CONTROL - Send angle to ESP32 immediately!
    fetch('/setAngle?angle=' + angle)
        .then(response => response.text())
        .then(data => console.log('Servo moved to: ' + angle + '°'))
        .catch(error => console.error('Error:', error));
}

function showTab(tab) {
    document.querySelectorAll('.tab').forEach(t => t.classList.remove('active'));
    event.target.classList.add('active');
}

function syncToOptimal() {
    const optimal = parseInt(document.getElementById('optimalTiltStat').textContent);
    slider.value = optimal;
    slider.oninput();
    
    fetch('/setAngle?angle=' + optimal)
        .then(response => response.text())
        .then(data => console.log(data));
}

function updateDashboard() {
    fetch('/data')
        .then(response => response.json())
        .then(data => {
            // IP & Location
            document.getElementById('ipAddress').textContent = data.ipAddress || '192.168.4.1';
            document.getElementById('city').textContent = data.city || 'Chennai';
            document.getElementById('region').textContent = data.region || 'Tamil Nadu';
            document.getElementById('country').textContent = data.country || 'India';
            
            // Time
            const now = new Date();
            document.getElementById('localTime').textContent = now.toLocaleTimeString('en-US', { 
                hour: '2-digit', minute: '2-digit', second: '2-digit', hour12: true 
            });
            document.getElementById('currentDate').textContent = now.toLocaleDateString('en-US', {
                weekday: 'long', month: 'long', day: 'numeric', year: 'numeric'
            });
            
            // Season
            const month = now.getMonth() + 1;
            let season = 'Spring';
            if (month >= 6 && month <= 8) season = 'Monsoon';
            else if (month >= 9 && month <= 11) season = 'Autumn';
            else if (month >= 12 || month <= 2) season = 'Winter';
            document.getElementById('season').textContent = season;
            
            // Sun Position
            document.getElementById('azimuth').textContent = data.azimuth.toFixed(1) + '°';
            document.getElementById('elevation').textContent = data.elevation.toFixed(1) + '°';
            document.getElementById('sunrise').textContent = pad(data.sunriseHour) + ':' + pad(data.sunriseMin) + ' AM';
            document.getElementById('solarNoon').textContent = pad(data.noonHour) + ':' + pad(data.noonMin) + ' PM';
            document.getElementById('sunset').textContent = pad(data.sunsetHour) + ':' + pad(data.sunsetMin) + ' PM';
            document.getElementById('coordinates').textContent = data.latitude.toFixed(3) + '°, ' + data.longitude.toFixed(3) + '°';
            
            // Sun Status
            const statusEl = document.getElementById('sunStatus');
            const alertEl = document.getElementById('alertBox');
            if (data.isDaytime) {
                statusEl.className = 'sun-status day';
                statusEl.textContent = '☀️ Sun above horizon · Daytime';
                alertEl.style.display = 'none';
            } else {
                statusEl.className = 'sun-status night';
                statusEl.textContent = '🌙 Sun below horizon · Night';
                alertEl.style.display = 'flex';
            }
            
            // Optimal Angle
            document.getElementById('optimalTiltStat').textContent = data.optimalAngle + '°';
            const optimalPos = (data.optimalAngle / 90) * 100;
            document.getElementById('optimalMarker').style.left = optimalPos + '%';
            
            // Sun Path Animation
            const sunPath = document.getElementById('sunPath');
            const sunMarker = document.getElementById('sunMarker');
            const azimuth = data.azimuth;
            sunPath.style.transform = `translate(-50%, -50%) rotate(${azimuth - 90}deg)`;
            
            // Weather Data
            if (data.weatherValid) {
                // Weather icon mapping
                const iconMap = {
                    'Clear': '☀️',
                    'Clouds': '☁️',
                    'Rain': '🌧️',
                    'Drizzle': '🌦️',
                    'Thunderstorm': '⛈️',
                    'Snow': '❄️',
                    'Mist': '🌫️',
                    'Smoke': '🌫️',
                    'Haze': '🌫️',
                    'Dust': '🌫️',
                    'Fog': '🌫️',
                    'Sand': '🌫️',
                    'Ash': '🌫️',
                    'Squall': '💨',
                    'Tornado': '🌪️'
                };
                
                const weatherIcon = iconMap[data.weatherCondition] || '🌤️';
                document.getElementById('weatherIconLarge').textContent = weatherIcon;
                document.getElementById('weatherTemp').textContent = Math.round(data.temperature) + '°C';
                document.getElementById('weatherCondition').textContent = data.weatherDescription;
                document.getElementById('feelsLike').textContent = Math.round(data.feelsLike) + '°C';
                document.getElementById('humidity').textContent = data.humidity + '%';
                document.getElementById('cloudCoverage').textContent = data.cloudCoverage + '%';
                document.getElementById('windSpeed').textContent = data.windSpeed.toFixed(1) + ' km/h';
                document.getElementById('tempRange').textContent = 
                    Math.round(data.tempMin) + '° / ' + Math.round(data.tempMax) + '°';
            } else {
                document.getElementById('weatherCondition').textContent = 'Weather data unavailable';
            }
            
            document.getElementById('updateTime').textContent = new Date().toLocaleTimeString();
        })
        .catch(error => console.error('Error:', error));
}

function pad(num) {
    return num < 10 ? '0' + num : num;
}

updateDashboard();
setInterval(updateDashboard, 3000);
</script>
</body>
</html>
)rawliteral";

// ============================================
// MODE SELECTION & INITIALIZATION
// ============================================

void selectMode() {
  Serial.println("\n╔════════════════════════════════════════╗");
  Serial.println("║     SELECT LOCATION MODE               ║");
  Serial.println("╚════════════════════════════════════════╝\n");
  Serial.println("MODE 1: 🛰️  GPS Module");
  Serial.println("MODE 2: 🌐 IP Geolocation\n");
  Serial.println("Enter '1' or '2':");
}

void checkModeSelection() {
  if (Serial.available()) {
    char input = Serial.read();
    if (input == '1') { currentMode = MODE_GPS; modeSelected = true; initGPSMode(); }
    else if (input == '2') { currentMode = MODE_IP; modeSelected = true; initIPMode(); }
    while (Serial.available()) Serial.read();
  }
}

void initGPSMode() {
  Serial.println("\n[✓] GPS Mode Selected!");
  gpsSerial.begin(GPS_BAUD, SERIAL_8N1, GPS_RX_PIN, GPS_TX_PIN);
  locationData.source = "GPS";
  startAccessPoint();
}

void updateGPSData() {
  while (gpsSerial.available() > 0) {
    if (gps.encode(gpsSerial.read())) {
      if (gps.location.isValid()) {
        locationData.latitude = gps.location.lat();
        locationData.longitude = gps.location.lng();
        locationData.locationValid = true;
      }
      if (gps.date.isValid() && gps.time.isValid()) {
        locationData.year = gps.date.year();
        locationData.month = gps.date.month();
        locationData.day = gps.date.day();
        locationData.hour = gps.time.hour();
        locationData.minute = gps.time.minute();
        locationData.second = gps.time.second();
        locationData.timeValid = true;
      }
    }
  }
}

void initIPMode() {
  Serial.println("\n[✓] IP Mode Selected!");
  WiFi.mode(WIFI_STA);
  WiFi.begin(wifi_ssid, wifi_password);
  
  int attempts = 0;
  while (WiFi.status() != WL_CONNECTED && attempts < 20) {
    delay(500);
    Serial.print(".");
    attempts++;
  }
  
  if (WiFi.status() == WL_CONNECTED) {
    Serial.println("\n[✓] WiFi Connected!");
    getIPGeolocation();
    getInternetTime();
    getWeatherData();  // Get weather data!
    WiFi.disconnect();
  }
  
  locationData.source = "IP";
  startAccessPoint();
}

void getIPGeolocation() {
  HTTPClient http;
  http.begin("http://ip-api.com/json/?fields=status,country,city,regionName,lat,lon");
  
  if (http.GET() == 200) {
    DynamicJsonDocument doc(1024);
    deserializeJson(doc, http.getString());
    
    if (doc["status"] == "success") {
      locationData.latitude = doc["lat"];
      locationData.longitude = doc["lon"];
      locationData.city = doc["city"].as<String>();
      locationData.country = doc["country"].as<String>();
      locationData.region = doc["regionName"].as<String>();
      locationData.locationValid = true;
      Serial.println("[✓] Location: " + locationData.city);
    }
  }
  http.end();
}

void getInternetTime() {
  configTime(gmtOffset_sec, daylightOffset_sec, ntpServer);
  struct tm timeinfo;
  if (getLocalTime(&timeinfo)) {
    locationData.year = timeinfo.tm_year + 1900;
    locationData.month = timeinfo.tm_mon + 1;
    locationData.day = timeinfo.tm_mday;
    locationData.hour = timeinfo.tm_hour;
    locationData.minute = timeinfo.tm_min;
    locationData.second = timeinfo.tm_sec;
    locationData.timeValid = true;
    Serial.println("[✓] Time synchronized!");
  }
}

void getWeatherData() {
  if (!locationData.locationValid) return;
  
  Serial.println("\n[*] Getting weather data from WeatherAPI.com...");
  
  HTTPClient http;
  // WeatherAPI.com endpoint
  String url = "http://api.weatherapi.com/v1/current.json?key=" + 
               String(weatherApiKey) + 
               "&q=" + String(locationData.latitude, 4) + "," + String(locationData.longitude, 4) +
               "&aqi=no";
  
  http.begin(url);
  int httpCode = http.GET();
  
  if (httpCode == 200) {
    String payload = http.getString();
    DynamicJsonDocument doc(2048);
    deserializeJson(doc, payload);
    
    // Parse WeatherAPI.com response format
    weatherData.temperature = doc["current"]["temp_c"];
    weatherData.feelsLike = doc["current"]["feelslike_c"];
    weatherData.humidity = doc["current"]["humidity"];
    weatherData.cloudCoverage = doc["current"]["cloud"];
    weatherData.windSpeed = doc["current"]["wind_kph"];
    weatherData.condition = doc["current"]["condition"]["text"].as<String>();
    weatherData.description = doc["current"]["condition"]["text"].as<String>();
    
    // WeatherAPI.com uses different icon codes - map to emoji
    int isDay = doc["current"]["is_day"];
    String conditionText = weatherData.condition;
    conditionText.toLowerCase();
    
    // Set icon based on condition
    if (conditionText.indexOf("sunny") >= 0 || conditionText.indexOf("clear") >= 0) {
      weatherData.icon = isDay ? "Clear" : "Clear";
    } else if (conditionText.indexOf("rain") >= 0) {
      weatherData.icon = "Rain";
    } else if (conditionText.indexOf("drizzle") >= 0) {
      weatherData.icon = "Drizzle";
    } else if (conditionText.indexOf("thunder") >= 0) {
      weatherData.icon = "Thunderstorm";
    } else if (conditionText.indexOf("snow") >= 0) {
      weatherData.icon = "Snow";
    } else if (conditionText.indexOf("mist") >= 0 || conditionText.indexOf("fog") >= 0) {
      weatherData.icon = "Mist";
    } else if (conditionText.indexOf("cloud") >= 0 || conditionText.indexOf("overcast") >= 0) {
      weatherData.icon = "Clouds";
    } else {
      weatherData.icon = "Clouds";
    }
    
    // Min/Max not in current endpoint, use current temp
    weatherData.tempMin = weatherData.temperature - 2;
    weatherData.tempMax = weatherData.temperature + 2;
    
    weatherData.dataValid = true;
    weatherData.lastUpdate = millis();
    
    Serial.println("[✓] Weather data obtained!");
    Serial.print("    Temperature: ");
    Serial.print(weatherData.temperature);
    Serial.println("°C");
    Serial.print("    Condition: ");
    Serial.println(weatherData.condition);
    Serial.print("    Humidity: ");
    Serial.print(weatherData.humidity);
    Serial.println("%");
  } else {
    Serial.print("[✗] Weather API Error: ");
    Serial.println(httpCode);
    Serial.println("    Check your API key at weatherapi.com");
    weatherData.dataValid = false;
  }
  
  http.end();
}

// ============================================
// WEB SERVER
// ============================================

void startAccessPoint() {
  WiFi.mode(WIFI_AP);
  WiFi.softAP(ap_ssid, ap_password);
  Serial.println("\n[✓] Dashboard: http://" + WiFi.softAPIP().toString());
  
  server.on("/", handleRoot);
  server.on("/data", handleData);
  server.on("/setAngle", handleSetAngle);
  server.begin();
  
  Serial.println("\nSYSTEM READY!\n");
}

void handleRoot() {
  server.send(200, "text/html", htmlPage);
}

void handleData() {
  if (locationData.locationValid && locationData.timeValid) {
    sunPosition = calculateSunPosition(
      locationData.latitude, locationData.longitude,
      locationData.year, locationData.month, locationData.day,
      locationData.hour, locationData.minute, locationData.second
    );
    servoControl.optimalAngle = calculateOptimalTilt(locationData.latitude, locationData.month);
  }
  
  String json = "{";
  json += "\"ipAddress\":\"192.168.4.1\",";
  json += "\"city\":\"" + locationData.city + "\",";
  json += "\"region\":\"" + locationData.region + "\",";
  json += "\"country\":\"" + locationData.country + "\",";
  json += "\"latitude\":" + String(locationData.latitude, 6) + ",";
  json += "\"longitude\":" + String(locationData.longitude, 6) + ",";
  json += "\"azimuth\":" + String(sunPosition.azimuth, 2) + ",";
  json += "\"elevation\":" + String(sunPosition.elevation, 2) + ",";
  json += "\"isDaytime\":" + String(sunPosition.isDaytime ? "true" : "false") + ",";
  json += "\"sunriseHour\":" + String(sunPosition.sunrise_hour) + ",";
  json += "\"sunriseMin\":" + String(sunPosition.sunrise_min) + ",";
  json += "\"noonHour\":" + String(sunPosition.noon_hour) + ",";
  json += "\"noonMin\":" + String(sunPosition.noon_min) + ",";
  json += "\"sunsetHour\":" + String(sunPosition.sunset_hour) + ",";
  json += "\"sunsetMin\":" + String(sunPosition.sunset_min) + ",";
  json += "\"currentAngle\":" + String(servoControl.currentAngle) + ",";
  json += "\"optimalAngle\":" + String(servoControl.optimalAngle) + ",";
  json += "\"weatherValid\":" + String(weatherData.dataValid ? "true" : "false") + ",";
  json += "\"temperature\":" + String(weatherData.temperature, 1) + ",";
  json += "\"feelsLike\":" + String(weatherData.feelsLike, 1) + ",";
  json += "\"tempMin\":" + String(weatherData.tempMin, 1) + ",";
  json += "\"tempMax\":" + String(weatherData.tempMax, 1) + ",";
  json += "\"humidity\":" + String(weatherData.humidity) + ",";
  json += "\"cloudCoverage\":" + String(weatherData.cloudCoverage) + ",";
  json += "\"windSpeed\":" + String(weatherData.windSpeed, 1) + ",";
  json += "\"weatherCondition\":\"" + weatherData.condition + "\",";
  json += "\"weatherDescription\":\"" + weatherData.description + "\",";
  json += "\"weatherIcon\":\"" + weatherData.icon + "\"";
  json += "}";
  
  server.send(200, "application/json", json);
}

void handleSetAngle() {
  if (server.hasArg("angle")) {
    int angle = server.arg("angle").toInt();
    setServoAngle(angle);
    server.send(200, "text/plain", "Angle set to " + String(angle) + "°");
  }
}

// ============================================
// SETUP & LOOP
// ============================================

void setup() {
  Serial.begin(115200);
  delay(2000);
  
  Serial.println("\n╔════════════════════════════════════════╗");
  Serial.println("║   ESP32 SOLAR TRACKER DASHBOARD        ║");
  Serial.println("╚════════════════════════════════════════╝\n");
  
  locationData.locationValid = false;
  locationData.timeValid = false;
  
  initServo();
  selectMode();
}

void loop() {
  if (!modeSelected) {
    checkModeSelection();
    return;
  }
  
  server.handleClient();
  
  if (currentMode == MODE_GPS) updateGPSData();
  
  updateServoPosition();
}
